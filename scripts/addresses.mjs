/** Address of a result in the reader view, as it is written in the Markdown files. */
export const readerAddress = (site, slug, id, statement) => `${site}?paper=${slug}&result=${id}${statement ? `&statement=${statement}` : ''}&view=reading`;

/** Address of a paper: its description beside the graph of its results. */
export const paperAddress = (site, slug) => `${site}?paper=${slug}`;
