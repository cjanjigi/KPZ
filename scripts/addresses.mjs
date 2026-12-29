/** Address of a result in the reader view, as it is written in the Markdown files. */
export const readerAddress = (site, slug, id, statement) => `${site}?paper=${slug}&result=${id}${statement ? `&statement=${statement}` : ''}&view=reading`;
